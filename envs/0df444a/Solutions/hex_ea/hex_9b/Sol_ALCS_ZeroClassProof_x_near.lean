-- Prove2me | solution 1 for ALCS.ZeroClassProof.x_near
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:32.779056+00:00
-- url     : https://prove2.me/submissions/f246e97a-96b1-4ff3-92e1-ae2142e398bd

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
open ALCS.ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
namespace ALCS.ZeroClassProof
theorem _root_.solution (n : ℕ) : ‖S.Φ (h S n)‖ - err n ≤ ‖x S n‖ :=
  (data S n).near
end ALCS.ZeroClassProof
