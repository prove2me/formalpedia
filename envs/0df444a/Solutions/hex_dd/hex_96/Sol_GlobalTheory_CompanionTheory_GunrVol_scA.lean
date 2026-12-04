-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrVol.scA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:41.771974+00:00
-- url     : https://prove2.me/submissions/7df65689-cc89-45ec-baa7-098f817c5924

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
import Theorems.hex_1f.hex_41.Thm_GlobalTheory_CompanionTheory_GunrVol_fv_sc
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_CompanionTheory_GunrVol_continuous_crd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finFE
attribute [local instance] isModTopA
attribute [local instance] isTopRingA
variable {d : ℕ} (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
include bs
namespace GlobalTheory.CompanionTheory.GunrVol
theorem _root_.solution : SecondCountableTopology (Fv F v ⊗[F] E) := by
  haveI := fv_sc v
  let e := (Algebra.TensorProduct.basis (Fv F v) bs).equivFun
  let h : (Fv F v ⊗[F] E) ≃ₜ (Fin d → Fv F v) :=
    { e.toEquiv with
      continuous_toFun := continuous_pi fun k => continuous_crd bs v k
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  exact h.secondCountableTopology
end GlobalTheory.CompanionTheory.GunrVol
