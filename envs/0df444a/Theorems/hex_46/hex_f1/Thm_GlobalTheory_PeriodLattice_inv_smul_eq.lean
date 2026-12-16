-- Prove2me | Theorems.hex_46.hex_f1.Thm_GlobalTheory_PeriodLattice_inv_smul_eq
-- name    : GlobalTheory.PeriodLattice.inv_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:36:53.594031+00:00
-- url     : https://prove2.me/theorems/46f1da1f-0f6d-5148-83d0-3e78cf774833
-- title:
--   Period Lattice: inv smul eq
-- statement:
--   The Period Lattice construction uses the inv smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L50-L65

import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodLattice
open GlobalTheory.GrpTangent
variable {E : Type} {V : Type*} [AddCommGroup E] [AddCommGroup V] [Module ℂ V] (L : AddSubgroup E)

theorem GlobalTheory.PeriodLattice.inv_smul_eq (Q : L →+ V) {x : E} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n • x ∈ L) (h' : m • x ∈ L) :
    (n : ℂ)⁻¹ • Q ⟨n • x, h⟩ = (m : ℂ)⁻¹ • Q ⟨m • x, h'⟩ := by sorry
