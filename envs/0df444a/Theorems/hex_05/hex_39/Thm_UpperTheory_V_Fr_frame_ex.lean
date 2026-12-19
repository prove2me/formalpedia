-- Prove2me | Theorems.hex_05.hex_39.Thm_UpperTheory_V_Fr_frame_ex
-- name    : UpperTheory.V.Fr.frame_ex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:52:05.307412+00:00
-- url     : https://prove2.me/theorems/0539c049-bc75-5fec-bfb2-7ed133536716
-- title:
--   Fr: frame ex
-- statement:
--   The Fr construction uses the frame ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameEx.lean#L126-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FrameEx.lean#L126-L160

import Definitions.hex_08.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EtaleSimplicialCochainSchemeSectionExtensionNatu
import Definitions.hex_9b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AuxwEx
import Definitions.hex_80.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Ufacts
import Definitions.hex_a1.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FieldEx
import Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LinkEx
import Definitions.hex_82.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_OkBasic
import Definitions.hex_da.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Strict
import Definitions.hex_9f.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusGaloisFieldFourCompatibility
import Definitions.hex_8c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_RankLeOfCardLe
import Definitions.hex_c8.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ClrkTr
import Definitions.hex_8e.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_Imports
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ToZModEqOne
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_EqOneOfPow
import Definitions.hex_97.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ResH1SurjectiveOfIsomorphism
import Definitions.hex_b0.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_B1p
import Definitions.hex_0b.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_PsiLocalPairEqLocal
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_CastToZModPowOne
import Definitions.hex_34.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrameEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance 10000] DivisionSemiring.to_moduleIsTorsionFree
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Pr UpperTheory.V.Fr UpperTheory.V

theorem UpperTheory.V.Fr.frame_ex :
    GC.Hypotheses₂ → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) l] (η : G ℚ Ω →* ℤˣ) (Ψ : G ℚ Ω →* Oˣ) (σ : G ℚ Ω) (B : ValuationSubring Ω) (M : ℕ) (Hb : Subgroup (G ℚ Ω)), Gen l η Ψ σ B M Hb → ∀ Q : ℕ, Q ≠ 0 → HasFrameW l η Ψ σ B M Q := by sorry
