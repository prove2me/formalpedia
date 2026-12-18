-- Prove2me | Theorems.hex_35.hex_f4.Thm_GlobalTheory_DualLineHt_log_pn_neg
-- name    : GlobalTheory.DualLineHt.log_pn_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:46:59.381022+00:00
-- url     : https://prove2.me/theorems/35f4c2c9-bf23-57ed-a31a-2dc152ace02f
-- title:
--   Dual Line Ht: log pn neg
-- statement:
--   The Dual Line Ht construction uses the log pn neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L35-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualLineHeightNeg.lean#L35-L76

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAdditiveInSymbols
import Definitions.hex_5d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaRationalFunction
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightSupportFinite
import Definitions.hex_ad.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLineHeightNeg
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.DualLineHt
variable {D : D7} (O : Setup D) (x : ToroidalCompactificationData O.s) (c : O.s.Comp)

theorem GlobalTheory.DualLineHt.log_pn_neg (w : Sym D.host.E →₀ ℤ) {σ : D.what₂.LL →+* ℂ} (p : Pts (O.var c) σ) :
    Real.log ((cxSt D.what₂.LL).pn _ σ _ (refMet x O.Φ c σ (expo O.S.Dw (-w)))
        ((cxSt D.what₂.LL).cx _ σ ((eqn (divOf (O.Φ.C c) (expo O.S.Dw (-w))) (under p))⁻¹ : (O.var c).Fnˣ)) p) / 2 =
      -(Real.log ((cxSt D.what₂.LL).pn _ σ _ (refMet x O.Φ c σ (expo O.S.Dw w))
        ((cxSt D.what₂.LL).cx _ σ ((eqn (divOf (O.Φ.C c) (expo O.S.Dw w)) (under p))⁻¹ : (O.var c).Fnˣ)) p) / 2) -
      Real.log ‖valAt p.1 ((eqn (divOf (O.Φ.C c) (expo O.S.Dw w)) (under p) *
        eqn (divOf (O.Φ.C c) (expo O.S.Dw (-w))) (under p) : (O.var c).Fnˣ) : (O.var c).Fn)‖ := by sorry
