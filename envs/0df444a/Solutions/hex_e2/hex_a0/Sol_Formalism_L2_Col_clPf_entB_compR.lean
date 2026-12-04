-- Prove2me | solution 1 for Formalism.L2.Col.clPf_entB_compR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:04:45.809027+00:00
-- url     : https://prove2.me/submissions/f6f42684-502b-440e-bd1c-0ce33a1e0158

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_49.hex_67.Thm_Formalism_L2_Col_clPf_sum_fIdx
import Theorems.hex_28.hex_f4.Thm_Formalism_L2_Col_clPf_bEnt_compR
import Theorems.hex_10.hex_18.Thm_Formalism_L2_Col_ocbBEnt_entB
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {k₀ n' c' n c : ℕ} (hk : k₀ ≤ n) (hk' : k₀ ≤ n') (y : HomE E (n' + c') (n + c))
    (κ : Sp E (n' + c') →ₗ[E] Sp E (n' + c')) {p p' : ℕ} (hp : p < n + c) (hp' : p' < n' + c') :
    LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (y ∘ₗ κ) p p' =
      ∑ v ∈ Finset.range (n' + c'), LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) y p v *
        LocE.entB q k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) κ v p' := by
  rw [ocbBEnt_entB, clPf_bEnt_compR hq0 y κ (symFIdx_lt hk hp) (symFIdx_lt hk' hp'),
    Fin.sum_univ_eq_sum_range (fun m => ocbBEnt n' n q y (LocE.fIdx k₀ c n p) m * ocbBEnt n' n' q κ m (LocE.fIdx k₀ c' n' p')) (n' + c'),
    ← clPf_sum_fIdx hk']
  rfl
end Formalism.L2.Col
