-- Prove2me | solution 1 for GlobalTheory.TwBridgeInhab.locChar_q
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:34:48.954148+00:00
-- url     : https://prove2.me/submissions/004ca334-001f-4eaf-9768-ea587cb530f9

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_29.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompletionTwistDataChainColumns
import Theorems.hex_37.hex_a4.Thm_GlobalTheory_TwBridgeInhab_valuation_self
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridgeInhab
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
theorem solution {P : HeightOneSpectrum (𝓞 E)} (q : ℕ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (h0 : 0 < q) (cq : K)
    (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) : LocE.locChar q cq χ (q : E) = cq := by
  have hqE : (q : E) ≠ 0 := by exact_mod_cast h0.ne'
  have h1 : redP P (1 : E) = 1 := by
    have h3 : (1 : E) = algebraMap (𝓞 E) E 1 := (map_one _).symm
    rw [h3, reduction_coe, map_one]
  have hu : IsUnit (redP P (1 : E)) := by rw [h1]; exact isUnit_one
  unfold LocE.locChar
  rw [valuation_self P q hq h0, zpow_one, zpow_one, div_self hqE]
  unfold LocE.unitV
  rw [dif_pos hu]
  have h2 : hu.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, h1]; rfl)
  rw [h2, map_one, Units.val_one, mul_one]
