-- Prove2me | solution 1 for LocMassOrdND.stabilizer_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:58.616405+00:00
-- url     : https://prove2.me/submissions/3899c744-59b7-44c6-9f90-92c16b48bf58

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_b1.hex_a7.Thm_LocMassOrdKv_continuous_act
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE
import Theorems.hex_76.hex_f2.Thm_LocMassOrdSF_t2_tensor_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdND
theorem _root_.solution {r : ℕ} (P : Frame E n r) :
    IsClosed (S0 (Fv F v) σ J P : Set (HA (Fv F v) σ J)) := by
  have := LocMassOrdSF.t2_tensor_product (F := F) (E := E) (Fv F v)
  have hcont : Continuous (fun h : HA (Fv F v) σ J => h • ratTup (F := F) (Fv F v) (F0 P)) := by
    refine continuous_pi fun a => ?_
    exact continuous_act σ J v (ratTup (F := F) (Fv F v) (F0 P) a)
  have e : (S0 (Fv F v) σ J P : Set (HA (Fv F v) σ J)) =
      {h : HA (Fv F v) σ J | h • ratTup (F := F) (Fv F v) (F0 P) = ratTup (F := F) (Fv F v) (F0 P)} := by
    ext h
    exact MulAction.mem_stabilizer_iff
  rw [e]
  exact isClosed_eq hcont continuous_const
end LocMassOrdND
