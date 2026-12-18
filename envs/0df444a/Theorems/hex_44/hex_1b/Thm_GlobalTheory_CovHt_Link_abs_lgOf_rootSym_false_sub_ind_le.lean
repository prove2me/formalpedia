-- Prove2me | Theorems.hex_44.hex_1b.Thm_GlobalTheory_CovHt_Link_abs_lgOf_rootSym_false_sub_ind_le
-- name    : GlobalTheory.CovHt.Link.abs_lgOf_rootSym_false_sub_ind_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:51:09.501881+00:00
-- url     : https://prove2.me/theorems/441bed64-d1a9-57f9-a9b1-1af09f06f71c
-- title:
--   Link: abs lg Of root Sym false sub ind le
-- statement:
--   The Link construction uses the abs lg Of root Sym false sub ind le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogRootSymbolDifferenceHeight.lean#L14-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogRootSymbolDifferenceHeight.lean#L14-L54

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComparisonOnPoints
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
import Definitions.hex_39.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRootSymbolDifferenceHeight
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.abs_lgOf_rootSym_false_sub_ind_le : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (B : ℝ) (x : DV.Rt D.what₂.Tau N) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (e : Ext v) (y : AlgPt (Φ.C k).Y), |lgOf (Φ.C k) (rootSym S.Dw (fun _ => false) none (DV.tauEmb D x.1) x.2) v e y - lgOf (Φ.C k) (rootSym S.Dw (ArIn.ind (setB κ B)) none (DV.tauEmb D x.1) x.2) v e y| ≤ htLog κ B v := by sorry
