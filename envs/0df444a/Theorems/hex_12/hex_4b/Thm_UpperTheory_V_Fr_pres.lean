-- Prove2me | Theorems.hex_12.hex_4b.Thm_UpperTheory_V_Fr_pres
-- name    : UpperTheory.V.Fr.pres
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:09:29.237396+00:00
-- url     : https://prove2.me/theorems/124b638a-3023-582e-9836-a496905ef1ca
-- title:
--   Fr: pres
-- statement:
--   The Fr construction uses the pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/HasObs.lean#L26-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/HasObs.lean#L26-L124

import Definitions.hex_b1.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_DefIso
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_7b.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ConjVal
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrOpen
import Definitions.hex_da.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBstab
import Definitions.hex_23.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBdim
import Definitions.hex_ca.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBrig
import Definitions.hex_6a.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCfix
import Definitions.hex_d5.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrDual
import Definitions.hex_67.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrGood
import Definitions.hex_e6.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrRes
import Definitions.hex_c6.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCount
import Definitions.hex_62.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrSetlift
import Definitions.hex_dc.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LcMatrix
import Definitions.hex_9e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_BorelProjectionIsTwoCocycle
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCocv
import Definitions.hex_15.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ValSubOneMap
import Definitions.hex_f7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrTsurj
import Definitions.hex_d0.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_GgMapOfGL
import Definitions.hex_0a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_TanFinite
import Definitions.hex_1c.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrMazur
import Definitions.hex_b5.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HasObs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.pres :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ (x : Ideal S.A) (L : S.Loc x), L.Pres := by sorry
