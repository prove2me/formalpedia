-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:02:44.86949+00:00
-- url     : https://prove2.me/submissions/8341fff6-823f-4ea2-b6ac-fe966ecba011

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Theorems.hex_b2.hex_ca.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__A_mem_A__e590d2f89110
import Theorems.hex_e5.hex_6b.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_range_rep
import Theorems.hex_72.hex_bf.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_rep_mem
import Theorems.hex_b0.hex_f8.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_rep_9e18212c1f16

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34.ModelFPf
theorem _root_.solution {u : LA W T π' c} (hu : u ∈ LinearMap.range (toLA W T π' c ⊤)) :
    γLA W T π' c u ∈ LinearMap.range (toLA W T π' c ⊤) := by
  obtain ⟨m, a, y, hy, rfl⟩ := range_rep W T π' c u hu
  rw [γLA_rep]
  exact rep_mem W T π' c _ (fun j => γA_mem_AΔ W _ (a j).2) y hy
end Formalism.MainNotions.N.Ln34.ModelFPf
