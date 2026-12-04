-- Prove2me | Theorems.hex_26.hex_31.Thm_GlobalTheory_T_isCrys_of_split_alt
-- name    : GlobalTheory.T.isCrys_of_split_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:17:32.196697+00:00
-- url     : https://prove2.me/theorems/2631098e-71b8-5a6f-96d4-3348c6646620
-- title:
--   T: is Crys of split alt
-- statement:
--   The T construction uses the is Crys of split alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrysOfSplitStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrysOfSplitStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfSplit
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_92.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfSplitStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCrys_of_split_alt : ∀ {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL] {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] (ρ : Representation LL G V) {n : ℕ} (e : Module.Basis (Fin n) Qp V) [FiniteDimensional Qp LL] (W : Matrix (Fin n) (Fin n) B), IsUnit W.det → (∀ g, (Matrix.of fun i j => algebraMap Qp B (e.repr (ρ g (e j)) i)) * W.map (PD.actB g) = W) → Formalism.WeaklyAdmissibleFiltrations.IsCrys PD ρ := by sorry
