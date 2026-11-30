-- Prove2me | solution 1 for SPGT.S58.outcome1_enlargement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:11:26.609719+00:00
-- url     : https://prove2.me/submissions/fd99f041-da11-4352-bc2a-afab775b6f37

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

import Theorems.hex_1b.hex_c2.Thm_SPGT_S58_outcome1_parity
import Theorems.hex_6e.hex_5f.Thm_SPGT_S58_outcome1_construct

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hnd : IsK4Graph J → ¬ IsDegenerateApp J R)
    (P : List V) (hP : IsInducedPath G P) (hPd : ∀ z ∈ P, z ∉ appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (c₁ c₂ : W ⊕ (W × W × ℕ)) (hc₁ : IsHVertex J R c₁) (hc₂ : IsHVertex J R c₂)
    (hnb : ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b))
    (hd₁ : ∀ x ∈ HDelta J R c₁, G.Adj p₁ x) (hd₂ : ∀ x ∈ HDelta J R c₂, G.Adj p₂ x)
    (hoth : ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
      (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) :
    EnlargementAppearsNondeg J G := by
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  exact outcome1_construct G J hJ R hR hnd P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth
    ⟨col, hcol, outcome1_parity G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth col hcol⟩
