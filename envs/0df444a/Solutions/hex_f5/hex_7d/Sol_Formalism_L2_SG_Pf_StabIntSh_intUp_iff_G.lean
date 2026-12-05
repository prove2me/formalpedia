-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.intUp_iff_G
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:50:08.096997+00:00
-- url     : https://prove2.me/submissions/762a7710-3746-47a8-a23b-435238d7ef88

import Mathlib
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Theorems.hex_47.hex_71.Thm_Formalism_L2_SG_Pf_StabIntSh_mem_R_split
import Theorems.hex_6d.hex_26.Thm_P2M_Formalism_L2_SG_Pf_StabIntSh_e__G_up_fa1a5e19b7b5
import Theorems.hex_3f.hex_0a.Thm_P2M_Formalism_L2_SG_Pf_StabShape__Of_diag_6d0ef6a86407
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
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA hs
theorem solution {a b : MatR D} (ha : IsLoUni a) (hb : IsUpUni b) :
    Formalism.MainNotions.S.TieN.IntUp (M p) (StabShape.ρOf δ M p a b) ↔
      ∀ i j : Fin (D.R.rS + 1), j < i →
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1 ∈ 𝒪[(D.s.atP p).Fp] ∧
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2 ∈ 𝒪[(D.s.atP p).Fp] ∧
        ∃ t ∈ 𝒪[(D.s.atP p).Fp], γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1 -
          γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2 = (g.q : (D.s.atP p).Fp) * t := by
  have hr : StabShape.ρOf δ M p a b = StabShape.ρG g.e (D.s.atP p).ιE (frFac δ p) a b := by
    simp only [StabShape.ρOf, hs]
  constructor
  · intro h i j hji
    have := (mem_R_split M p g hs _).1 (h.2.2 j i)
    rw [hr, e_ρG_up δ M hA p g hs a b i j hji] at this
    exact this
  · intro h
    refine ⟨StabShape.ρOf_diag δ M (hA p) a b ha hb, fun i j hji => ?_, fun i j => ?_⟩
    · rw [hr]; simp [StabShape.ρG, (hb i j).1 hji, (ha j i).1 hji]
    · rcases lt_trichotomy i j with hij | rfl | hji
      · rw [mem_R_split M p g hs, hr, e_ρG_up δ M hA p g hs a b j i hij]; exact h j i hij
      · rw [StabShape.ρOf_diag δ M (hA p) a b ha hb]; exact Subring.one_mem _
      · rw [hr]; simp [StabShape.ρG, (hb i j).1 hji, (ha j i).1 hji, ← Prod.zero_eq_mk]
