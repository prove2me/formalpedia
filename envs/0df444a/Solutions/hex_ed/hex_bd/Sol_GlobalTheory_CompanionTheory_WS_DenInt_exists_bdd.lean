-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.DenInt.exists_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:37.180423+00:00
-- url     : https://prove2.me/submissions/a604775a-ce65-41ff-b983-ba0b5ba2fec3

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.DenInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WS.DenInt
theorem _root_.solution {Ψ : F × F → ℂ} (h : IsSB Ψ) :
    ∃ m : ℤ, ∀ x y : F, Ψ (x, y) ≠ 0 → x ∈ valBall F m ∧ y ∈ valBall F m := by
  obtain ⟨-, hc⟩ := h
  obtain ⟨k, hk⟩ := hc.isCompact.elim_directed_cover
    (fun k : ℤ => (valBall F (-k) : Set F) ×ˢ (valBall F (-k) : Set F))
    (fun k => (isOpen_valBall _).prod (isOpen_valBall _))
    (by
      rintro ⟨x, y⟩ -
      refine Set.mem_iUnion.mpr ⟨max (-ord x) (-ord y), ?_, ?_⟩
      · exact valBall_antitone (by omega) (mem_valBall_ord (x := x))
      · exact valBall_antitone (by omega) (mem_valBall_ord (x := y)))
    (fun a b => ⟨max a b,
      Set.prod_mono (valBall_antitone (by omega)) (valBall_antitone (by omega)),
      Set.prod_mono (valBall_antitone (by omega)) (valBall_antitone (by omega))⟩)
  exact ⟨-k, fun x y hxy => hk (subset_tsupport _ hxy)⟩
end GlobalTheory.CompanionTheory.WS.DenInt
