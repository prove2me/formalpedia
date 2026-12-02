-- Prove2me | Theorems.hex_34.hex_c6.Thm_Besicovitch_endpointGramCleared_eq
-- name    : Besicovitch.endpointGramCleared_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:54.106154+00:00
-- url     : https://prove2.me/theorems/34c61794-cac1-528f-b566-4b6fbcfff8fd
-- title:
--   Besicovitch: endpoint Gram Cleared eq
-- statement:
--   The Besicovitch construction uses the endpoint Gram Cleared eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L229-L259
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L229-L259

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch

theorem Besicovitch.endpointGramCleared_eq (s B : ℝ) (hq : 2 * s + 1 ≠ 0) :
    endpointGramCleared s B = 4 * (2 * s + 1) ^ 4 * endpointGramResidual (2 * s) B := by sorry
