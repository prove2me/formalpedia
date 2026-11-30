-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WachCoordinates_Br_ext_of__2f2a1b8498d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:11.277545+00:00
-- url     : https://prove2.me/submissions/1024acab-0ffc-48f3-8893-b2ac79562dab

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Theorems.hex_bf.hex_d9.Thm_Formalism_MainNotions_WachCoordinates_Br_ext_of
import Theorems.hex_f0.hex_04.Thm_Formalism_MainNotions_WachCoordinates_Br_unitBasis_of
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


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
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
    {I : BaseId W} {T Y : LocLat G Qp LL O}
variable {e : W.DD W.one} {ι : LatHom T.L Y.L} {π : LatHom Y.L W.one.L} {E : W.DD Y}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution [NeZero n] (hU : UnitGen W e) (hH : HodgeExact PD LL O) (hX : BKExt W e)
    (hcr : IsCrys PD T.ρ) (C : Coord W I T) (C₀ : Coord W I W.one) (e₀ : C₀.V)
    (he₀ : ∀ i, C₀.t i e₀ = (letE i : LetA O n) • e) :
    ∀ κ ∈ Zf C, ∃ (R : RealExt C C₀) (hE : R.Exact),
      IsSESLat (Qp := Qp) R.ι R.π ∧ CrysLat PD R.Y ∧ (R.ext hE).Rep e₀ κ.1 κ.2 := by
  have hone : IsCrys PD W.one.ρ := by
    obtain ⟨Y', ι', π', hses, hcY, -⟩ := hX T hcr 0 (by convert (latticeFiniteCohomology PD T.L).zero_mem using 1; exact map_zero _)
    exact (hH.2.1 T Y' W.one ι' π' hses hcY).2.1.2.2.2
  exact ext_of (unitBasis_of hU hone) hX hcr hone C C₀ e₀ he₀
end Formalism.MainNotions.WachCoordinates.Br
