-- Prove2me | solution 1 for GlobalTheory.LFun.IsSatVecU.of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:49.707648+00:00
-- url     : https://prove2.me/submissions/7bc16afa-fcf4-4f04-8876-d541be2f74ef

import Mathlib
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a8.hex_44.Thm_GlobalTheory_LFun_heckeVec_comp_symm_congr
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_LFun_mem_fixed_comp_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ J L} {h : w.under (𝓞 F) = v} {ρ : Representation ℂ (GLoc σ J v) V} {x : V} {B B' : Multiset ℂˣ}
namespace GlobalTheory.LFun
namespace IsSatVecU
theorem _root_.solution {c : w.adicCompletion E →+* w.adicCompletion E} {e e' : GLoc σ J v ≃* GU c n}
    (he : IsInertChart σ J L h c e) (he' : IsInertChart σ J L h c e') {ϖ : w.adicCompletion E} {q : ℕ}
    {α : Fin (n / 2) → ℂˣ} (hx : IsSatVecU ϖ q (ρ.comp e.symm.toMonoidHom) x α) :
    IsSatVecU ϖ q (ρ.comp e'.symm.toMonoidHom) x α := by
  have hf := (mem_fixed_comp_symm e he.2.2).1 hx.2.1
  obtain ⟨k, hk, hc⟩ := he.exists_conj he'
  exact ⟨hx.1, (mem_fixed_comp_symm e' he'.2.2).2 hf, fun t ht => by
    rw [heckeVec_comp_symm_congr e e' he.2.2 hk hc ht.1 hf, hx.2.2 t ht]⟩
end IsSatVecU
end GlobalTheory.LFun
