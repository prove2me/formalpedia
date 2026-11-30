-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.inPM_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:32.158503+00:00
-- url     : https://prove2.me/submissions/0b32dd30-bfba-479a-8a7d-492b297d612f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_sub
import Theorems.hex_f0.hex_44.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_smul_N__98bc269b34db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
theorem _root_.solution {T : LocLat G Qp LL O} {M : ℕ} (hR : RingA W)
    (h1 : ∀ x ∈ W.NΔ T, ∃ y ∈ W.NΔ T, W.φD T (W.π₀ ^ M • x) = (W.π₀ ^ M * Formalism.MainNotions.WachCoordinates.qP W) • y)
    (h2 : ∀ w : W.DD T, InPM T M w → ∃! z : W.DD T, InPM T M z ∧ W.φD T z - z = w)
    {a b : W.DD T} (ha : InPM T M a) (hb : InPM T M b) (he : W.φD T a - a = W.φD T b - b) : a = b := by
  have hq : Formalism.MainNotions.WachCoordinates.qP W ∈ W.AΔ := by
    show W.π₀ + ((PD.p : ℕ) : LetA O n) ∈ W.AΔ
    exact W.AΔ.add_mem hR.1 (Subalgebra.natCast_mem _ _)
  have hφ : ∀ {c : W.DD T}, InPM T M c → InPM T M (W.φD T c) := by
    rintro c ⟨y, hy, rfl⟩
    obtain ⟨y', hy', he'⟩ := h1 y hy
    exact ⟨Formalism.MainNotions.WachCoordinates.qP W • y', smul_NΔ T hq hy', by rw [he', mul_smul]⟩
  exact (h2 _ (inPM_sub (hφ ha) ha)).unique ⟨ha, rfl⟩ ⟨hb, he.symm⟩
end Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
