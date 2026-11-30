-- Prove2me | solution 1 for Formalism.L2.G.LevAtGH.le_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:19:54.877138+00:00
-- url     : https://prove2.me/submissions/b5924e9e-b1d1-4795-8e8f-ebb046008877

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_de.hex_9b.Thm_Formalism_L2_G_HU_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable {σE : E →ₐ[F] E} {J : Matrix (Fin N) (Fin N) E} {gp : Fin 2 → ℕ}
    {splitG : ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal →
      E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    {Lb : Submodule (𝓞 E) (Fin N → E)}
    {Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F))}
    {H : ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal → Subgroup (GL (Fin N) (resV F v))}
    {Z : Type} [CommGroup Z]
namespace Formalism.L2.G
namespace LevAtGH
theorem _root_.solution (X : LevAtGH σE J gp splitG Lb Uloc H) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F))
    (h : (gp i : 𝓞 F) ∈ v.asIdeal) : Uloc v ≤ HU σE J v (splitG i v h) (X.frG i v h) ⊤ := by
  rw [X.Uloc_g i v h]
  exact HU_mono σE J v _ _ (_root_.le_top)
end LevAtGH
end Formalism.L2.G
