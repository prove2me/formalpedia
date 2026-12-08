-- Prove2me | solution 1 for Formalism.L2.Col.Deco.yOfAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:30:32.662269+00:00
-- url     : https://prove2.me/submissions/6b957949-6364-423b-b410-0c238dd9fa5d

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco
theorem _root_.solution {d : Deco E n ST SG} {w : SG} {f : Sp E n ≃ₗ[E] Sp E n} (hf : d.IsLift w f)
    (v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) (z : Sp E n) :
    d.yOfAt v w z ↔ ∀ i : Fin n, IntAt w.1 ((qOf w.1 : E) * f.symm z i) ∧ redP w.1 ((qOf w.1 : E) * f.symm z i) = v w i := by
  have e : (qOf w.1 : E) • z = f ((qOf w.1 : E) • f.symm z) := by rw [map_smul, LinearEquiv.apply_symm_apply]
  unfold Deco.yOfAt
  rw [e, hf.1, ciMem_stdAt]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine ⟨h1 i, ?_⟩
    rw [hf.2 _ ((ciMem_stdAt _ _).2 h1)] at h2
    exact congrFun h2 i
  · intro h
    have h1 : ∀ i, IntAt w.1 (((qOf w.1 : E) • f.symm z) i) := fun i => (h i).1
    refine ⟨h1, ?_⟩
    rw [hf.2 _ ((ciMem_stdAt _ _).2 h1)]
    funext i
    exact (h i).2
end Deco
end Formalism.L2.Col
