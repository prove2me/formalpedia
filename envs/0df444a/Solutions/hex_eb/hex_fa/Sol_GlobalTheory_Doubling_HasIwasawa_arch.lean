-- Prove2me | solution 1 for GlobalTheory.Doubling.HasIwasawa.arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:08:39.732737+00:00
-- url     : https://prove2.me/submissions/eebda492-9c88-4894-a100-c5028eec5b3b

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_44.hex_df.Thm_GlobalTheory_Doubling_mem_KAd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
omit [NumberField E]
namespace GlobalTheory.Doubling
namespace HasIwasawa
theorem _root_.solution (hI : HasIwasawa σ Q (KAd σ Q L a)) (w : InfinitePlace F) :
    HasIwasawa σ Q (KArch σ Q w (bc (compInf F E w) a)) := fun g => by
  obtain ⟨p, k, hk, e⟩ := hI (embArch σ Q w g)
  exact ⟨projArchP w p, _, (mem_KAd.1 hk).2 w, by rw [coe_projArchP, ← map_mul, ← e, projArch_embArch_self]⟩
end HasIwasawa
end GlobalTheory.Doubling
