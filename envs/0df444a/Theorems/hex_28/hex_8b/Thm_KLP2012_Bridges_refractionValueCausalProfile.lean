-- Prove2me | Theorems.hex_28.hex_8b.Thm_KLP2012_Bridges_refractionValueCausalProfile
-- name    : KLP2012.Bridges.refractionValueCausalProfile
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:52:05.908908+00:00
-- url     : https://prove2.me/theorems/288b3824-ba97-59ce-bc84-22b38462eb42
-- title:
--   Causal representation of the refracted payout value
-- statement:
--   At an interior fitted threshold, regroup the two oriented integrals in the payout formula into a single causal convolution.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory Set Filter KLP2012
open scoped NNReal Topology
noncomputable section

theorem KLP2012.Bridges.refractionValueCausalProfile (W V : ℝ → ℝ) (q δ r b : ℝ) (hb : 0<b)
    (hV0 : ∀ x<0,V x=0) (hVc : ContinuousOn V (Ici 0))
    (hWc : ContinuousOn (deriv W) (Ioi 0))
    (hFit : deriv W b=hFunction V W q δ r b) (hH : hFunction V W q δ r b≠0) :
    let H := hFunction V W q δ r b
    let f (t : ℝ) := deriv W (b+t)-H
    ∀ x : ℝ,refractionValue V W q δ r b x=
      W x/H+δ/H*(∫ y in Ioi (0:ℝ),V y*f (max (x-b-y) 0))  := by sorry
