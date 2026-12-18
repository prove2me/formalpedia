-- Prove2me | Theorems.hex_48.hex_b7.Thm_GlobalTheory_DefiniteBC_GoodModel_rank_one
-- name    : GlobalTheory.DefiniteBC.GoodModel.rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:23:45.533315+00:00
-- url     : https://prove2.me/theorems/48b78be1-dfd3-5e3d-aaca-8e234e1665a5
-- title:
--   Good Model: rank one
-- statement:
--   The Good Model construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspReadGIffCuspReadT.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspReadGIffCuspReadT.lean#L56-L59

import Mathlib
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DivisibleGroupTowerCompatibility
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsLocEqOfIsLocComp
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspReadGIffCuspReadT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.DefiniteBC GlobalTheory.RowTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DefiniteBC GlobalTheory.DefiniteBC.GoodModel
attribute [local instance] host_isCMField
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.DefiniteBC.GoodModel.rank_one {rc : RecMap A} (h : CuspReadG rc) (P : CuspSub H.E 1) (hc : P.IsCsd) :
    ∃ π : A.CG 1, A.csd π ∧ (∀ w σ, P.IsLocComp w σ → A.locG π w = rc w 1 σ) ∧
      ∀ τ m, P.HasInfChar τ m → A.infG π τ = m := by sorry
