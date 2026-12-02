-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.OmegaRestriction.form_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:07:47.425176+00:00
-- url     : https://prove2.me/submissions/b021bdb1-2e04-4e9d-81a7-421a730b4dc7

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Theorems.hex_6c.hex_3a.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_lifts_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.Onto.OmegaRestriction
theorem _root_.solution {V : Z.Opens} {a : ℕ} {g₀ : Sec q V} {g : Fin a → Sec q V} {c c' : HV q V a a}
    (hc : IsForm q V g₀ g c) (hc' : IsForm q V g₀ g c') : c = c' := by
  obtain ⟨Λ⟩ := lifts_nonempty q V
  obtain ⟨f, hf, rfl, hfs⟩ := hc Λ
  obtain ⟨f', hf', rfl, hfs'⟩ := hc' Λ
  have e : f = f' := funext fun s => Subtype.ext ((hfs s).trans (hfs' s).symm)
  subst e
  rfl
end CrystallineSemistableComparison.Onto.OmegaRestriction
