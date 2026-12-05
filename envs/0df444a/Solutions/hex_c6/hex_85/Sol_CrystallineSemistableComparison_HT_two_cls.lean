-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.two_cls
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:42.360908+00:00
-- url     : https://prove2.me/submissions/a76ef69e-ac9a-4cb8-9c86-60d1cf2b2b03

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle
import Theorems.hex_70.hex_62.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_pull_transport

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
theorem solution {R : Type} [CommRing R] {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
    {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R)) (S₀ : SubF F) (S : SubF F') (h₀) (c : R) (h)
    (G : C'' ⥤ C') (x : H S₀.fn 2) (w : Cn ((G ⋙ m.G) ⋙ F) 2)
    (hx : ∃ (z₀ : Cn ((G ⋙ m.G) ⋙ S₀.fn) 2) (hz₀ : d _ 2 z₀ = 0), (∀ s, (show S₀.S _ from z₀ s).1 = w s) ∧
      (cx _).cls z₀ hz₀ = (Mor.restrict S₀.fn (G ⋙ m.G)).pull 2 x)
    (z : Cn (G ⋙ F') 2) (hz : d _ 2 z = 0) (y : H F' 2) (hy : (cx _).cls z hz = (Mor.restrict F' G).pull 2 y)
    (hv : ∀ z' : Cn (G ⋙ F') 2, (∀ s, z' s = m.τ _ (w s)) → ∀ s, z' s = (c • z) s) :
    (Mor.restrict S.fn G).pull 2 ((subMor m S₀ S h₀).pull 2 x) = (Mor.restrict S.fn G).pull 2 ((mulTo c S h).pull 2 y) := by
  obtain ⟨z₀, hz₀, hP, hx⟩ := hx
  obtain ⟨ha, e₂⟩ := GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport S₀.fn S.fn (subMor m S₀ S h₀) G x z₀ hz₀ hx
  obtain ⟨hb, f₂⟩ := GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport F' S.fn (mulTo c S h) G y z hz hy
  refine e₂.symm.trans (Eq.trans ?_ f₂)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => Subtype.ext
    ((congrArg (m.τ _) (hP s)).trans (hv (fun s => m.τ _ (w s)) (fun _ => rfl) s))))
