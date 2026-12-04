-- Prove2me | solution 1 for Formalism.L2.Col.heckeCommAll_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:24:48.718468+00:00
-- url     : https://prove2.me/submissions/2e42df53-1242-47e4-a103-4397dad67342

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_0d.hex_17.Thm_Formalism_L2_Col_heckeI_comm_heckeD
import Theorems.hex_19.hex_52.Thm_Formalism_L2_Col_heckeI_comm_heckeI_ne
import Theorems.hex_80.hex_24.Thm_Formalism_L2_Col_InertOff_ne_of_mem
import Theorems.hex_b4.hex_81.Thm_Formalism_L2_Col_InertOff_ne_split
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem
import Theorems.hex_15.hex_29.Thm_Formalism_L2_Col_heckeOperators_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (S0 : Set (HeightOneSpectrum (𝓞 E)))
    (hsame : ∀ (P : LevOffI ST SG S0) (s t : List ℕ), Commute (heckeFamI c S0 (P, s)) (heckeFamI c S0 (P, t))) :
    HeckeCommAll c S0 := by
  have mixed : ∀ (x : LevOffI ST SG S0 × List ℕ) (y : LevOff ST SG S0 × ℕ),
      Commute (heckeFamI c S0 x) (heckeFam c S0 y) := by
    intro x y
    obtain ⟨h1, h2⟩ := InertOff.ne_split x.1 y.1
    exact heckeI_comm_heckeD c x.1.2.1 h1 h2 (fun R => x.1.ne_of_mem (Or.inl (Or.inr R.2)))
      (fun w => x.1.ne_of_mem (Or.inr w.2)) (fun R => SplitOff.ne_of_mem y.1 (Or.inl (Or.inr R.2)))
      (fun w => SplitOff.ne_of_mem y.1 (Or.inr w.2)) x.2 y.2
  rintro (x | x) (y | y)
  · exact heckeOperators_commute c S0 x y
  · exact (mixed y x).symm
  · exact mixed x y
  · by_cases h : x.1.1 = y.1.1
    · obtain ⟨P, s⟩ := x
      obtain ⟨Q, t⟩ := y
      have e : P = Q := Subtype.ext h
      subst e
      exact hsame P s t
    · exact heckeI_comm_heckeI_ne c x.1.2.1 y.1.2.1 h (fun R => x.1.ne_of_mem (Or.inl (Or.inr R.2)))
        (fun w => x.1.ne_of_mem (Or.inr w.2)) (fun R => y.1.ne_of_mem (Or.inl (Or.inr R.2)))
        (fun w => y.1.ne_of_mem (Or.inr w.2)) x.2 y.2
end Formalism.L2.Col
