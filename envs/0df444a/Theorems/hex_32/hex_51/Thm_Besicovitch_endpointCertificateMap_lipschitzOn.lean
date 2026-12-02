-- Prove2me | Theorems.hex_32.hex_51.Thm_Besicovitch_endpointCertificateMap_lipschitzOn
-- name    : Besicovitch.endpointCertificateMap_lipschitzOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:37.931152+00:00
-- url     : https://prove2.me/theorems/3251fdf1-1c14-5408-90d4-a42623165ae6
-- title:
--   Besicovitch: endpoint Certificate Map lipschitz On
-- statement:
--   The normalized fixed-point map is Lipschitz with exact constant `10⁻⁹`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L428-L436
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L428-L436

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

theorem Besicovitch.endpointCertificateMap_lipschitzOn :
    LipschitzOnWith (1 / 10 ^ 9 : ℝ≥0) endpointCertificateMap endpointCertificateBox := by sorry
