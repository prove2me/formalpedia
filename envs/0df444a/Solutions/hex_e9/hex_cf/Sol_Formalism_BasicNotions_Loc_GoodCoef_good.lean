-- Prove2me | solution 1 for Formalism.BasicNotions.Loc.GoodCoef.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:28:16.337024+00:00
-- url     : https://prove2.me/submissions/2656473e-279f-4337-be38-ed01ffc4f8b8

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_99.hex_bd.Def_Formalism_LocalRingCardinality_DataKernels
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_74.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DataS
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField IsDedekindDomain
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.BasicNotions.Loc
namespace GoodCoef
theorem _root_.solution {N : ℕ} {K LL : FinExt l} {s : ℕ} (h : GoodCoef N LL)
    (hK : ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] Om l) (x : ↥K.1), τ x ∈ LL.1) (hs : l ^ s ∣ Nat.lcm l N) (h1 : 1 ≤ s)
    (h2 : l = 2 → 2 ≤ s) (hle : K.1 ≤ Ks K s) : Good K s LL := by
  refine ⟨h1, h2, hle, fun τ x => ?_⟩
  have e2 : ∀ y : ↥(Ks K s), τ.liftNormal (Om l) (y : Om l) = τ y := fun y => AlgHom.liftNormal_commutes τ (Om l) y
  have key : Ks K s ≤ LL.1.comap (τ.liftNormal (Om l)) := by
    refine sup_le (fun y hy => ?_) (IntermediateField.adjoin_le_iff.2 fun y hy => ?_)
    · exact hK ((τ.liftNormal (Om l)).comp K.1.val) ⟨y, hy.1⟩
    · refine h _ ?_
      obtain ⟨c, hc⟩ := hs
      have hy' : y ^ (l ^ s) = 1 := hy
      rw [← map_pow, hc, pow_mul, hy', one_pow, map_one]
  rw [← e2]
  exact key x.2
end GoodCoef
end Formalism.BasicNotions.Loc
