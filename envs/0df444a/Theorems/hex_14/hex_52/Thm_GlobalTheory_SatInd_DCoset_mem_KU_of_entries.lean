-- Prove2me | Theorems.hex_14.hex_52.Thm_GlobalTheory_SatInd_DCoset_mem_KU_of_entries
-- name    : GlobalTheory.SatInd.DCoset.mem_KU_of_entries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:08.838872+00:00
-- url     : https://prove2.me/theorems/14521c47-3202-5d5e-8cd5-3c7081d99779
-- title:
--   DCoset: mem KU of entries
-- statement:
--   The DCoset construction uses the mem KU of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L143-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L143-L168

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SatInd.DCoset.mem_KU_of_entries {σ : K →+* K} {n : ℕ} (g : GU σ n)
    (h1 : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
      (((g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j) ≤ 1)
    (h2 : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
      ((((g⁻¹ : GU σ n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j) ≤ 1) :
    g ∈ KU σ n := by sorry
