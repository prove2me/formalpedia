-- Prove2me | Theorems.hex_39.hex_8c.Thm_P2M_RH_GlobalTheory_UnitaryBC_exists_conj_polyFun_3cae034050da4432
-- name    : P2M_RH_GlobalTheory_UnitaryBC_exists_conj_polyFun_3cae034050da4432
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:25.087983+00:00
-- url     : https://prove2.me/theorems/398c0fa9-668a-5476-8658-0be68e5512e5
-- title:
--   P2 M RH Global Theory Unitary BC exists conj poly Fun 3cae034050da4432: P2 M RH Global Theory Unitary BC exists conj poly Fun 3cae034050da4432
-- statement:
--   The P2 M RH Global Theory Unitary BC exists conj poly Fun 3cae034050da4432 construction uses the P2 M RH Global Theory Unitary BC exists conj poly Fun 3cae034050da4432 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjPolynomialDefiniteUnitaryRational.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjPolynomialDefiniteUnitaryRational.lean#L29-L48

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_59.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjPolynomialDefiniteUnitaryRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC

theorem P2M_RH_GlobalTheory_UnitaryBC_exists_conj_polyFun_3cae034050da4432 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : ℂ ≃+* ℂ), ∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, ∃ p' ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, ∀ γ ∈ ratU E n, ∀ k : infU E n, cInf k.1 = cInf γ → p' k = σ (p k) := by sorry

alias «GlobalTheory».«UnitaryBC».«exists_conj_polyFun» := P2M_RH_GlobalTheory_UnitaryBC_exists_conj_polyFun_3cae034050da4432
