-- Prove2me | Theorems.hex_06.hex_31.Thm_GlobalTheory_Proof_datum_support_div_lattice_interior_intAt_sum
-- name    : GlobalTheory.Proof.datum_support_div_lattice_interior.intAt_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:55:53.57818+00:00
-- url     : https://prove2.me/theorems/0631a8fb-8728-53ea-854b-e9b6a946c127
-- title:
--   datum support div lattice interior: int At sum
-- statement:
--   The datum support div lattice interior construction uses the int At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeInterior.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeInterior.lean#L12-L15

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.datum_support_div_lattice_interior
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Proof.datum_support_div_lattice_interior.intAt_sum {P : HeightOneSpectrum (𝓞 E)} {ι : Type} (s : Finset ι) (f : ι → E)
    (h : ∀ i ∈ s, IntAt P (f i)) : IntAt P (∑ i ∈ s, f i) := by sorry
