-- Prove2me | solution 1 for PaperI.Split.dualcert_caseI
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:54:27.268484+00:00
-- url     : https://prove2.me/submissions/69e6e7a4-b932-417a-9612-653a987a908f

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (p s q : ℝ) (hs : 3 ≤ s) (hsp : s ≤ p) (hp : 3 ≤ p) (hq : 0 ≤ q) :
    ((2*p^2 - 2*p*q - q^2)/12) - p/2
      ≤ (((1 - q/(s-1)) - (p-s)/(p-2))/(s-2)) * (s*(s-1)*(s-2)/6)
          + (1/(p-2)) * ((p*(p-1)*(p-2) - s*(s-1)*(s-2))/6) := by
  have hrhs : (((1 - q/(s-1)) - (p-s)/(p-2))/(s-2)) * (s*(s-1)*(s-2)/6) + (1/(p-2)) * ((p*(p-1)*(p-2) - s*(s-1)*(s-2))/6) = (p*(p-1) - q*s)/6 := by
    grind;
  nlinarith [ mul_nonneg hq ( sub_nonneg.mpr hsp ), sq_nonneg q ]
end PaperI.Split
