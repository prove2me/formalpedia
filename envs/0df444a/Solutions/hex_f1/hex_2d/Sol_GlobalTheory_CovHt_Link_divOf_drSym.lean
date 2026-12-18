-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.divOf_drSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:46:28.498084+00:00
-- url     : https://prove2.me/submissions/890a8e30-6fe4-4524-b70f-6db680a89112

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLUBRangeOfMatch
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Theorems.hex_36.hex_87.Thm_GlobalTheory_CovHt_Link_expo_drSym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
variable {s : FinalTheorems S κ} (Φ : s.Flag) (k : s.Comp)
namespace GlobalTheory.CovHt.Link
theorem _root_.solution (la : AllWt.Weight S.Dw) : divOf (Φ.C k) (expo S.Dw (drSym la)) = (Φ.C k).Lw la := by
  rw [expo_drSym, GlobalTheory.ShFam.DeKeyTrue.divOf_neg_exOf]
end GlobalTheory.CovHt.Link
