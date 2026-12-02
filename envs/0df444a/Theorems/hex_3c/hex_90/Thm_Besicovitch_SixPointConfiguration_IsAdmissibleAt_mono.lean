-- Prove2me | Theorems.hex_3c.hex_90.Thm_Besicovitch_SixPointConfiguration_IsAdmissibleAt_mono
-- name    : Besicovitch.SixPointConfiguration.IsAdmissibleAt.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:50:21.302081+00:00
-- url     : https://prove2.me/theorems/3c90cc70-4a77-56bc-87d7-0ca4a32c8e1b
-- title:
--   Is Admissible At: mono
-- statement:
--   Raising the separation parameter only shrinks the admissible configuration class.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Configuration.lean#L68-L73
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Configuration.lean#L68-L73

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.SixPointConfiguration
variable {E : Type*}
variable [PseudoMetricSpace E]

theorem Besicovitch.SixPointConfiguration.IsAdmissibleAt.mono {configuration : SixPointConfiguration E} {s t : ℝ}
    (hst : s ≤ t) (h : configuration.IsAdmissibleAt t) : configuration.IsAdmissibleAt s := by sorry
