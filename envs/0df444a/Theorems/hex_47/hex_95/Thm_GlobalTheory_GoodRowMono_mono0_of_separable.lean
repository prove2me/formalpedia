-- Prove2me | Theorems.hex_47.hex_95.Thm_GlobalTheory_GoodRowMono_mono0_of_separable
-- name    : GlobalTheory.GoodRowMono.mono0_of_separable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:07.379478+00:00
-- url     : https://prove2.me/theorems/4795215a-7a96-563a-9e0b-54ee4c2c6880
-- title:
--   Good Row Mono: mono0 of separable
-- statement:
--   The Good Row Mono construction uses the mono0 of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTrivialEverywhere.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTrivialEverywhere.lean#L34-L38

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
noncomputable section
open GlobalTheory GlobalTheory.GoodRowMono
variable (D : D7)

theorem GlobalTheory.GoodRowMono.mono0_of_separable (T : GlobalTheory.RowTie.WDTie D.nd D.naut) {w : PlE D.host} (L : D.naut.LP w) {s : G D.host.E D.nd.Om}
    (hs : s ∈ Ine (F := D.host.E) (D.nd.plOm.1 w)) (h : (D.naut.inePol L s).Separable) : D.naut.mono0 L := by sorry
