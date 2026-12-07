-- Prove2me | solution 1 for GlobalTheory.T.character_values_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:33.711616+00:00
-- url     : https://prove2.me/submissions/1643b798-8c26-4958-972d-bc0f61fa8235

import Mathlib
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegral
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_3e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegralStatement
import Theorems.hex_17.hex_c7.Thm_GlobalTheory_CompanionTheory_LTPer_IntVal_integral_values


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ),
    Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)) →
    ∀ g, ∃ a : ↥(OL K), (a : ↥K.1) = ((χ g : (↥K.1)ˣ) : ↥K.1) := by
  first | exact @GlobalTheory.CompanionTheory.LTPer.IntVal.integral_values | exact GlobalTheory.CompanionTheory.LTPer.IntVal.integral_values | (intros; apply GlobalTheory.CompanionTheory.LTPer.IntVal.integral_values <;> assumption)
end _root_.GlobalTheory.T
