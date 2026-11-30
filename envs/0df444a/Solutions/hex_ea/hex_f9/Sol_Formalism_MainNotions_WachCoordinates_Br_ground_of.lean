-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.ground_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:32:07.947064+00:00
-- url     : https://prove2.me/submissions/252e9a55-2206-4458-a860-95d7083f6466

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Theorems.hex_e1.hex_d7.Thm_Formalism_MainNotions_WachCoordinates_Br_primBase_of
import Theorems.hex_90.hex_a6.Thm_Formalism_MainNotions_WachCoordinates_Br_exists_eO
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_52.hex_c8.Thm_Formalism_MainNotions_WachCoordinates_Br_u_eq_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (hR : Ring9 W) (hs : W.s = 1)
    (h3 : 3 ≤ PD.p) (hV : ValRing O v)
    (hcomp : IsAdicComplete (Ideal.span {(((PD.p : ℕ) : O))}) O) :
    ∃ (ϖ : O) (eO : ℕ) (x : Oˣ), Irreducible ϖ ∧ Formalism.ExponentWindows.E.PrimBase (baseIdOf hR).Bs ϖ eO ∧
      ((W.χΓ W.gam : Oˣ) : O) = 1 + ((baseIdOf hR).Bs.ℓ : O) * (x : O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨eO, he, hass⟩ := exists_eO W hϖ (not_isUnit_p W hV)
  obtain ⟨x, hx⟩ := u_eq_of W hV hs
  have hγ : W.gamK = W.gam := W.gamK_eq_one hs (by omega)
  exact ⟨ϖ, eO, x, hϖ, primBase_of hR hγ h3 he hass hcomp, hx⟩
end Formalism.MainNotions.WachCoordinates.Br
