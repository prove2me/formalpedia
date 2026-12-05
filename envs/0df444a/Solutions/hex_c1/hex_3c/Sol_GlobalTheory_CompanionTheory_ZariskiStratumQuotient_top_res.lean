-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZariskiStratumQuotient.top_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:09.687482+00:00
-- url     : https://prove2.me/submissions/7c3fc57d-1b15-4e3d-97b1-97856c5165b5

import Mathlib
import Definitions.hex_5c.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ResVq
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Definitions.hex_4d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittSiteQuotientRestrictBijective
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG CrystallineSemistableComparison.Pb.SubquotientResolution
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZariskiStratumQuotient
open GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (ρ : O →+* k)
theorem solution (m : ℕ) (c : WittVector l k) (j : ℕ) : Function.Bijective ((resVq q ρ m {⊤} c).pull j) := by
  exact CrystallineSemistableComparison.P.adj (sq (IdF.top (sW l (B.schFn q) ρ m).A) (IdF.span (sW l (B.schFn q) ρ m).A c)) (ιS q ρ m {⊤}) (backF q ρ m) (adjF q ρ m) j
