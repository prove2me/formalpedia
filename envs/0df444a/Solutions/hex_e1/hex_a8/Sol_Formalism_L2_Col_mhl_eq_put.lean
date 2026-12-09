-- Prove2me | solution 1 for Formalism.L2.Col.mhl_eq_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:00:36.107644+00:00
-- url     : https://prove2.me/submissions/baf61637-2f8e-4045-9ad7-3915aef73e07

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Theorems.hex_47.hex_98.Thm_Formalism_UG_P_afsplitE_snd
import Theorems.hex_fc.hex_de.Thm_Formalism_UG_P_afsplitE_snd_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n]
variable {hc n}
namespace Formalism.L2.Col
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hη : η ∈ UAd hc n)
    (h : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) η = 1) :
    η = rll_put n v (bc (prV (E := E) v) η) := by
  have h1 : (afsplitE hc.sig (1 : Matrix (Fin n) (Fin n) E) v ⟨η, hη⟩).2 = 1 :=
    (afsplitE_snd_eq_one hc.sig 1 v ⟨η, hη⟩).2 h
  have h2 : afsplitU v 1 η = 1 := by
    rw [← afsplitE_snd hc.sig (1 : Matrix (Fin n) (Fin n) E) v ⟨η, hη⟩]
    exact congrArg Subtype.val h1
  conv_lhs => rw [← afsplit_left v η, h2]
  rfl
end Formalism.L2.Col
