-- Prove2me | Theorems.hex_22.hex_52.Thm_P2M_GlobalTheory_CovHt_Link_ApxAlg_ratVal_pow__db00df100632
-- name    : P2M_GlobalTheory_CovHt_Link_ApxAlg_ratVal_pow__db00df100632
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:46:43.419802+00:00
-- url     : https://prove2.me/theorems/2252c066-6ec3-56c2-8e6d-2308594352ff
-- title:
--   P2 M Global Theory Cov Ht Link Apx Alg rat Val pow  db00df100632: P2 M Global Theory Cov Ht Link Apx Alg rat Val pow  db00df100632
-- statement:
--   The P2 M Global Theory Cov Ht Link Apx Alg rat Val pow  db00df100632 construction uses the P2 M Global Theory Cov Ht Link Apx Alg rat Val pow  db00df100632 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfSqNormEqExpGap.lean#L126-L130

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
open AlgebraicGeometry

theorem P2M_GlobalTheory_CovHt_Link_ApxAlg_ratVal_pow__db00df100632 {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {y : Pts Y σ} {a : Y.Fn}
    (ha : RegAt (under y) a) (n : ℕ) : ratVal (a ^ n) y = ratVal a y ^ n := by sorry

alias «GlobalTheory».«CovHt».«Link».«ApxAlg».«ratVal_pow'» := P2M_GlobalTheory_CovHt_Link_ApxAlg_ratVal_pow__db00df100632
