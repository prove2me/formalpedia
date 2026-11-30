-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.gamma_sub_one_in_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:44.988164+00:00
-- url     : https://prove2.me/submissions/c783ae38-a69e-4695-b785-aacb17e48d81

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_32.hex_41.Thm_Formalism_MainNotions_WachCoordinates_Br_mem_sm
import Theorems.hex_57.hex_72.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_t_mem_N__518e5102c82d
import Theorems.hex_a7.hex_e3.Thm_Formalism_MainNotions_WachCoordinates_Br_exists_t_letE
import Theorems.hex_f5.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_X
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_ef.hex_e8.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_sub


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
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hs : W.s = 1) (hp : PD.p ≠ 2) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (C : Coord W I T) :
    (latOf C).P9 := by
  intro i x hx
  have hg : W.gamK = W.gam := W.gamK_eq_one hs hp
  obtain ⟨x', hx', he⟩ := hmod.2 _ (t_mem_NΔ C i hx)
  obtain ⟨y, hyN, hy⟩ := exists_t_letE C i hx'
  refine (mem_sm _ _ _).2 ⟨y, hyN, C.t_inj i ?_⟩
  have h1 : C.t i ((latOf C).γ i x - x) = W.π₀ • x' := by
    rw [C.t_sub, t_γ, hg]
    exact he
  have h2 := C.t_letter i ((latOf C).γ i x - x)
  rw [h1] at h2
  rw [C.t_smul, hy, I.d_X, h1, smul_comm, h2]
end Formalism.MainNotions.WachCoordinates.Br
