-- Prove2me | Theorems.hex_2d.hex_24.Thm_UpperTheory_Gal_Seam_Spec_equi_entry
-- name    : UpperTheory.Gal.Seam.Spec.equi_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:39.536586+00:00
-- url     : https://prove2.me/theorems/2d24d2fa-6997-5753-b789-7653af3099e7
-- title:
--   Spec: equi entry
-- statement:
--   The Spec construction uses the equi entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L220-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/SpecOf.lean#L220-L234

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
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
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}

theorem UpperTheory.Gal.Seam.Spec.equi_entry (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (F : Frame (K := K) M.q n) (σ : ↥(Formalism.BasicNotions.Loc.GK K)) (c : F.Col) (i : Fin F.d) :
    algebraMap ℚ_[l] ℂ_[l] (Formalism.L2.LocGap.Gal.χQ l σ : ℚ_[l]) ^ (c.1 : ℕ) * (Hm P e hM F * F.rho σ) c i =
      Formalism.Per.σC (σ : Formalism.BasicNotions.Loc.GQ l) (Hm P e hM F c i) := by sorry
