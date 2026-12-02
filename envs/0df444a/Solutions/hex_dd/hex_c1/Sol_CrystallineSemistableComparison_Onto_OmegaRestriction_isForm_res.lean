-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.OmegaRestriction.isForm_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:15:48.800204+00:00
-- url     : https://prove2.me/submissions/7de8d450-ba55-4111-8834-a0d41609a009

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Theorems.hex_9b.hex_b5.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_ext_form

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
theorem _root_.solution {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) {a : ℕ} (g₀ : Sec q V)
    (g : Fin a → Sec q V) (c : HV q V a a) (hc : IsForm q V g₀ g c) :
    IsForm q V' (phi q h g₀) (fun j => phi q h (g j)) ((resU (G q a) k).pull a c) := by
  intro Λ'
  obtain ⟨f, hf, rfl, hfs⟩ := hc (ext q h Λ')
  refine ⟨(resU (G q a) k).pullC a f, ?_, rfl, fun s => ?_⟩
  · exact (CH.Mor.d_pullC _ a f).trans ((congrArg _ hf).trans (map_zero _))
  · exact (hfs (s ⋙ ObjectProperty.ιOfLE k)).trans (congrArg _ (ext_form q h k Λ' g₀ g s))
end CrystallineSemistableComparison.Onto.OmegaRestriction
