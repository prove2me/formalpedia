-- Prove2me | Theorems.hex_3b.hex_9f.Thm_UpperTheory_V_Lit_typeDual
-- name    : UpperTheory.V.Lit.typeDual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:03:19.615421+00:00
-- url     : https://prove2.me/theorems/3b9fd1cc-c414-52cb-adce-feb6c025e10f
-- title:
--   Lit: type Dual
-- statement:
--   The Lit construction uses the type Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KisinCrystalline/TypeDual.lean#L458-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KisinCrystalline/TypeDual.lean#L458-L462

import Definitions.hex_04.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinDefs
import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
import Definitions.hex_8c.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc UpperTheory.V.Lit GlobalTheory.Pst GlobalTheory.RegularRing GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation
open UpperTheory.V.Lit UpperTheory.V.Published

theorem UpperTheory.V.Lit.typeDual :
    ∀ (l : ℕ) [Fact l.Prime], TypeDual l := by sorry
