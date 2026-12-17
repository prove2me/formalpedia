-- Prove2me | Theorems.hex_05.hex_df.Thm_GlobalTheory_Mean4O_ht_mk_eq
-- name    : GlobalTheory.Mean4O.ht_mk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:45:44.802562+00:00
-- url     : https://prove2.me/theorems/05df4271-dca6-5959-b6ae-ecef90c5f257
-- title:
--   Mean4 O: ht mk eq
-- statement:
--   The Mean4 O construction uses the ht mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightWeightRootChange.lean#L48-L64

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}

theorem GlobalTheory.Mean4O.ht_mk_eq (D : Y.Dv) (n : ℕ+) (m m' : ∀ σ, C.Met Y σ D) (ci : InfinitePlace F → ℝ)
    (lg : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) {x : Y.X} (hx : IsClosed ({x} : Set Y.X)) :
    (Adl.mk D n m ci lg).ht x = (Adl.mk D n m' ci lg).ht x -
      (∑ σ : F →+* ℂ, ∑ᶠ (z : Pts Y σ) (_ : under z = x), lnRatio (m σ) (m' σ) z) /
        (((n : ℕ) : ℝ) * (Module.finrank ℚ F : ℝ) * (Nat.card {y : AlgPt Y // below y.1 = x} : ℝ)) := by sorry
