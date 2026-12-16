-- Prove2me | Theorems.hex_27.hex_5a.Thm_GlobalTheory_ProjHol_exists_vector
-- name    : GlobalTheory.ProjHol.exists_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:24:13.232234+00:00
-- url     : https://prove2.me/theorems/275a9cad-93c0-5e92-8dea-c7e33fadac4b
-- title:
--   Proj Hol: exists vector
-- statement:
--   The Proj Hol construction uses the exists vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicMapToProjectiveSpace.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicMapToProjectiveSpace.lean#L48-L57

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapTangentDifferential
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapToProjectiveSpace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Polynomial
open GlobalTheory.WeierstrassCurve (affineX affineY)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
open GroundTheory.Global.Elliptic
variable (Λ : PeriodPair) {Ω : ℂ} (W : WeierstrassCurve ℂ)

theorem GlobalTheory.ProjHol.exists_vector (hΩ : Ω ≠ 0) {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} (hf : ∀ j, IsEllipticFunction Λ (f j)) :
    ∃ v : ι → W.toAffine.CoordinateRing, ∀ᶠ z in codiscrete ℂ, ∀ e, IsEvalAt Λ W Ω z e →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ j, e (v j) = c * f j z := by sorry
