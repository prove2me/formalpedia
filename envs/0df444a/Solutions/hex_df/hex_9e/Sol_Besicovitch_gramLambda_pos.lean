-- Prove2me | solution 1 for Besicovitch.gramLambda_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:09.247451+00:00
-- url     : https://prove2.me/submissions/3720291e-481a-436f-9a99-9cee2c5a4fdd

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 0 < gramLambda := by norm_num [gramLambda]
end Besicovitch
