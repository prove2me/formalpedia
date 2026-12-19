-- Prove2me | Theorems.hex_42.hex_d1.Thm_UpperTheory_V_Fr_field_ex
-- name    : UpperTheory.V.Fr.field_ex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:46:26.641188+00:00
-- url     : https://prove2.me/theorems/42d12375-9abe-5b5d-b835-b54a768328c4
-- title:
--   Fr: field ex
-- statement:
--   The Fr construction uses the field ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FieldEx.lean#L24-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FieldEx.lean#L24-L155

import Definitions.hex_ac.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusSplitPrimeDatum
import Definitions.hex_a1.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FieldEx
import Theorems.hex_07.hex_7d.Thm_Formalism_L2_Host_Frame_galOf
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V

theorem UpperTheory.V.Fr.field_ex :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] (η : G ℚ Ω →* ℤˣ) (Ψ : G ℚ Ω →* Oˣ) (σ : G ℚ Ω) (B : ValuationSubring Ω) (M : ℕ) (Hb : Subgroup (G ℚ Ω)), Gen l η Ψ σ B M Hb → ∀ (m : ℕ) (U : Subgroup (G ℚ Ω)), UFacts l η Ψ M m U → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L) (_ : Algebra L Ω), IsAbelianGalois ℚ L ∧ upl Ω L = U ∧ galOf ℚ L Ω = U ⊓ η.ker := by sorry
