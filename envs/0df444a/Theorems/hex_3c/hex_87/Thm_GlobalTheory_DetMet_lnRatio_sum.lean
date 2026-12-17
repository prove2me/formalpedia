-- Prove2me | Theorems.hex_3c.hex_87.Thm_GlobalTheory_DetMet_lnRatio_sum
-- name    : GlobalTheory.DetMet.lnRatio_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:14:50.598501+00:00
-- url     : https://prove2.me/theorems/3c87c29d-55f2-5eb5-b786-b002a4cb1812
-- title:
--   Det Met: ln Ratio sum
-- statement:
--   The Det Met construction uses the ln Ratio sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean#L27-L53

import Mathlib
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped Classical
open GlobalTheory GlobalTheory.DetMet

theorem GlobalTheory.DetMet.lnRatio_sum {D : D7} (O : Setup D) (h : O.Core) (c : O.s.Comp) (R : Option ℝ) (σ : D.what₂.LL →+* ℂ)
    (z : Pts (O.var c) σ) {ι : Type} [Fintype ι] (n : ι → Letter O.S.Dw → ℤ) :
    lnRatio (O.met.hm c R σ (∑ i, n i)) (O.met.h0 c σ (∑ i, n i)) z =
      ∑ i, lnRatio (O.met.hm c R σ (n i)) (O.met.h0 c σ (n i)) z := by sorry
