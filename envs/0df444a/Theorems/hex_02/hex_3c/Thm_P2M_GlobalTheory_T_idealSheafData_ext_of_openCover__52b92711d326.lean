-- Prove2me | Theorems.hex_02.hex_3c.Thm_P2M_GlobalTheory_T_idealSheafData_ext_of_openCover__52b92711d326
-- name    : P2M_GlobalTheory_T_idealSheafData_ext_of_openCover__52b92711d326
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:01.650022+00:00
-- url     : https://prove2.me/theorems/023c2d1b-6932-477c-bba2-2e65471f4a1f
-- title:
--   P2 M Global Theory T ideal Sheaf Data ext of open Cover  52b92711d326: P2 M Global Theory T ideal Sheaf Data ext of open Cover  52b92711d326
-- statement:
--   The P2 M Global Theory T ideal Sheaf Data ext of open Cover  52b92711d326 construction uses the P2 M Global Theory T ideal Sheaf Data ext of open Cover  52b92711d326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafDataExtOfOpenCoverStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafDataExtOfOpenCoverStatement.lean#L8-L11

import Mathlib
import Definitions.hex_df.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCover
import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_a6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_idealSheafData_ext_of_openCover__52b92711d326 : ∀ {X : Scheme.{0}} {ι : Type u} (V : ι → Scheme.{0}) (f : ∀ i, V i ⟶ X),
    (∀ i, IsOpenImmersion (f i)) → (∀ x : X, ∃ i y, f i y = x) →
    ∀ (I I' : X.IdealSheafData), (∀ i, I.comap (f i) = I'.comap (f i)) → I = I' := by sorry

alias «GlobalTheory».«T».«idealSheafData_ext_of_openCover'» := P2M_GlobalTheory_T_idealSheafData_ext_of_openCover__52b92711d326
