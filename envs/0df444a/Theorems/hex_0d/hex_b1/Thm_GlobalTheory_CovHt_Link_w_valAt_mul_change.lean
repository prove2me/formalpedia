-- Prove2me | Theorems.hex_0d.hex_b1.Thm_GlobalTheory_CovHt_Link_w_valAt_mul_change
-- name    : GlobalTheory.CovHt.Link.w_valAt_mul_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:11:13.611225+00:00
-- url     : https://prove2.me/theorems/0db1de64-6665-56f7-a8f5-64c4c45ee056
-- title:
--   Link: w val At mul change
-- statement:
--   The Link construction uses the w val At mul change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormEqDrViaPower.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormEqDrViaPower.lean#L82-L92

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.w_valAt_mul_change {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (e : Ext v)
    (y : AlgPt Y) {Δ : Y.Dv} {t u : Y.Fnˣ} (ht : Δ.IsEqn (below y.1) t) (hu : Δ.IsEqn (below y.1) u) {f : Y.Fn}
    (hf : f ∈ Y.H0 Δ) :
    0 < e.w (valAt y.1 ((t * u⁻¹ : Y.Fnˣ) : Y.Fn)) ∧
      e.w (valAt y.1 (f * (u : Y.Fn))) * e.w (valAt y.1 ((t * u⁻¹ : Y.Fnˣ) : Y.Fn)) = e.w (valAt y.1 (f * (t : Y.Fn))) := by sorry
