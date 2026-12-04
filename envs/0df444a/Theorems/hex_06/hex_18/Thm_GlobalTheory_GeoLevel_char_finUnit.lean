-- Prove2me | Theorems.hex_06.hex_18.Thm_GlobalTheory_GeoLevel_char_finUnit
-- name    : GlobalTheory.GeoLevel.char_finUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:41:10.606383+00:00
-- url     : https://prove2.me/theorems/06186217-f143-5a4d-8104-85d00acdc25c
-- title:
--   Geo Level: char fin Unit
-- statement:
--   The Geo Level construction uses the char fin Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L139-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L139-L207

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}

theorem GlobalTheory.GeoLevel.char_finUnit {c : (AE D)ˣ →* Circle} {χ : HChar D.host.E} (hc : ChrEq c χ) (ht : ∀ P, χ.TameAt P)
    (Pg : Finset (Pl D.host.E)) (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ) (hres : ∀ P ∈ Pg, IsRes χ P (ch P))
    {x : (AE D)ˣ} (hx : FinUnit x) (X : Formalism.L2.Herm.intAf D.host.F D.host.E) (hX : unswap D X = finPart D (x : AE D))
    (u : ∀ P : Pg, (kP P.1)ˣ) (hu : ∀ P : Pg, (u P : kP P.1) = resS D.host.F P.1 X)
    (hoff : ∀ P ∉ Pg, χ.UnrAt P ∨ resS D.host.F P X = 1) :
    ((c x : Circle) : ℂ) = ∏ P : Pg, ((ch P.1 (u P) : ℂˣ) : ℂ) := by sorry
