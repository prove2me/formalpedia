-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppFrameW.entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:13.197975+00:00
-- url     : https://prove2.me/submissions/58581219-039d-478f-9213-4c542d5cba5c

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRho
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Theorems.hex_75.hex_24.Thm_Formalism_L2_SG_Pf_KppFrameW_coef
import Theorems.hex_7c.hex_48.Thm_Formalism_L2_SG_Pf_KppFrameW_redMatB_rep
import Theorems.hex_82.hex_4c.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_sub_right
import Theorems.hex_45.hex_15.Thm_Formalism_L2_SG_Pf_KppRedW_congW_of_sub
import Theorems.hex_a7.hex_21.Thm_Formalism_L2_SG_Pf_KppRedW_hhat_Lq_right
import Theorems.hex_28.hex_8d.Thm_Formalism_L2_SG_Pf_RedBasicsPf_stab_w
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFrameW
attribute [local instance] Ideal.Quotient.field
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} {m : ℕ}
namespace Formalism.L2.SG.Pf.KppFrameW
theorem _root_.solution [NeZero p] {fr frd : Fin m → Fin I.n → I.E ⊗[I.F] Af I.F} (hfrd : ∀ i, frd i ∈ I.Lf)
    {c : Fin m → Fin I.n → I.E} (hcL : ∀ j, c j ∈ I.L) (hc : ∀ j, fr j - iv I (c j) ∈ Lq I w)
    (hg : GramW w (fun j => iv I (c j)) frd) {x : I.Gf} (hx : x ∈ I.Kset) {N : Matrix (Fin m) (Fin m) (ZMod p)}
    (hN : RedMatB I w p c x N) (i j : Fin m) :
    CongW (w := w) p (hhat I (frd i) (I.fmat x *ᵥ fr j)) (N i j) := by
  have h1 := coef hfrd (fun k => DictLat.iv_mem I (hcL k)) hg (redMatB_rep hN j) i
  refine congW_of_sub h1 ?_
  rw [← hhat_sub_right, ← Matrix.mulVec_sub]
  exact hhat_Lq_right (hfrd i) (stab_w I w hx (hc j))
end Formalism.L2.SG.Pf.KppFrameW
