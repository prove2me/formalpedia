-- Prove2me | solution 2 for GlobalTheory.GalIsoBC.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:23.033667+00:00
-- url     : https://prove2.me/submissions/f8af4a89-86b3-4937-a1e1-3f87d25ad4d5

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwistStatement
import Definitions.hex_05.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightLocalisationRegularAlgebraicStatement
import Definitions.hex_49.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumpsStatement
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Theorems.hex_bb.hex_06.Thm_GlobalTheory_T_galois_rep_multiset_jumps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.GalIsoBC
namespace GlobalTheory.GalIsoBC
theorem _root_.solution {D : D7} (h0 : SumRepresentations.tie0 D) {i : D.nd.Loc} {a b : ℕ} {p q : ∀ w, D.naut.LP w}
    {m m' : (D.host.E →+* ℂ) → Multiset ℂ} (ha : Good D i a p m) (hb : Good D i b q m') :
    Good D i (a + b) (fun w => D.naut.lpSum (p w) (q w)) (fun τ => m τ + m' τ) := by
  obtain ⟨ρ, hρ⟩ := ha
  obtain ⟨ρ', hρ'⟩ := hb
  exact GlobalTheory.T.galois_rep_multiset_jumps D h0 i a b ρ ρ' p q m m' hρ hρ'
end GlobalTheory.GalIsoBC
