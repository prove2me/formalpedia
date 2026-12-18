-- Prove2me | Theorems.hex_39.hex_2f.Thm_GlobalTheory_PD_trF_locCoch_eq_finsum_fib
-- name    : GlobalTheory.PD.trF_locCoch_eq_finsum_fib
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:39:01.615058+00:00
-- url     : https://prove2.me/theorems/392faaff-b908-5bd4-82e6-5f16e707adf0
-- title:
--   PD: tr F loc Coch eq finsum fib
-- statement:
--   The PD construction uses the tr F loc Coch eq finsum fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceCechCochainFractionEqSumFibre.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceCechCochainFractionEqSumFibre.lean#L19-L33

import Mathlib
import Definitions.hex_4a.hex_86.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TcoMem
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_91.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LaurentConstantTermEqEvalOriginChartStatement
import Definitions.hex_c9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceFibreRingEqFinsumFibrePointsStatement
import Definitions.hex_a7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEvalOriginEqFibreTraceStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceCechCochainFractionEqSumFibre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.trF_locCoch_eq_finsum_fib : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → ∀ (τ : DR k K →ₗ[K] K), IsTop k K x τ → ∀ (ρ : F →ₗ[k] k), IsRes k x ρ → IsAlgClosed k → IsReduced ((rB k K x {0}) ⧸ (Ideal.span (Set.range fun j : Fin d => (⟨_, tco_mem k K x j⟩ : (rB k K x {0}))))) → ∀ h : (rB k K x {0}), trF k τ ρ (locCoch k K x h Finset.univ) = ∑ᶠ e : fib k K x, e.1 h := by sorry
