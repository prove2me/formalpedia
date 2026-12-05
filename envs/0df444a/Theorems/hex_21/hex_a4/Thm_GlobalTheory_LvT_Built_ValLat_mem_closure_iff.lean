-- Prove2me | Theorems.hex_21.hex_a4.Thm_GlobalTheory_LvT_Built_ValLat_mem_closure_iff
-- name    : GlobalTheory.LvT.Built.ValLat.mem_closure_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:45:21.59392+00:00
-- url     : https://prove2.me/theorems/21a4d1a0-7575-524e-92c4-29eca06c32fc
-- title:
--   Val Lat: mem closure iff
-- statement:
--   The Val Lat construction uses the mem closure iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L78-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemClosureIff.lean#L78-L125

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {n : ℕ}

theorem GlobalTheory.LvT.Built.ValLat.mem_closure_iff (σ : K →+* ℂ) (w : HeightOneSpectrum (𝓞 K)) (O : Subring K) (hO : ∀ x, x ∈ O ↔ w.valuation K x ≤ 1)
    (lam : ι → DomWeight n) (z : Pol ℂ ι n) :
    z ∈ AddSubgroup.closure {p | ∃ (r : K) (f : ι → MvPolynomial (Fin n × Fin n) ℤ), r ∈ O ∧ (∀ τ, f τ ∈ delSq ℤ n (lam τ)) ∧
      p = σ r • Formalism.MainNotions.product_first_zeroth_parts.ten (fun τ => MvPolynomial.map (Int.castRingHom ℂ) (f τ))} ↔
    ∃ z₀ ∈ localization₂ w.asIdeal (delStd K lam), z = MvPolynomial.map σ z₀ := by sorry
