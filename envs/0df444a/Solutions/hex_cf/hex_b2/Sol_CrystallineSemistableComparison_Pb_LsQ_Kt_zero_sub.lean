-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LsQ.Kt_zero_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:20:51.662101+00:00
-- url     : https://prove2.me/submissions/01b9e66b-6c54-4253-98ac-44c5bcd1ac5e

import Mathlib
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Definitions.hex_df.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompareQuotientBijectiveStatement
import Definitions.hex_d3.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijCov
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTransStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k}
namespace CrystallineSemistableComparison.Pb.LsQ
theorem _root_.solution (j : ℕ) : Subsingleton ((Kt l F ρ 0).H j) := by
  have hW : Subsingleton (Wc.Wm l k 0) := by
    refine Ideal.Quotient.subsingleton_iff.2 ?_
    rw [pow_zero, Ideal.span_singleton_one]
  have hT : ∀ T : (fl l F ρ 0).FullSubcategory, Subsingleton T.obj.B := fun T =>
    subsingleton_of_zero_eq_one (by rw [← map_zero T.obj.i, Subsingleton.elim (0 : Wc.Wm l k 0) 1, map_one])
  have hX : Subsingleton ((Kt l F ρ 0).X j) :=
    ⟨fun f g => funext fun s => @Subsingleton.elim _ (hT (s.obj (Fin.last j))) (f s) (g s)⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have : a = b := Subsingleton.elim a b
  subst this
  rfl
end CrystallineSemistableComparison.Pb.LsQ
