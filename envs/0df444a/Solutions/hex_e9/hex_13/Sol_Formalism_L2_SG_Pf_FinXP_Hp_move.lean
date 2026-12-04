-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.Hp_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:14:17.888812+00:00
-- url     : https://prove2.me/submissions/9a4bd86c-3f35-491f-9986-5f3015b8e851

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_29.hex_ee.Thm_Formalism_L2_SG_Pf_FinXP_UUE_move
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G K : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
    (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ G) (hf : ∀ a, frame K a = n (m (frame G a))) (hz : K.zt = n (m G.zt))
    (hLF : IsLift Λ F) (hLG : IsLift Λ G) :
    Hp Λ F K = (Hp Λ F G).map (n : S.V →ₗ[E] S.V) := by
  unfold Hp
  rw [UUE_move hn hm hf hz hLF hLG, orth_map_sat n hn.1.1]
end Formalism.L2.SG.Pf.FinXP
