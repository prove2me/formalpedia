-- Prove2me | solution 1 for GlobalTheory.BKIntegralToRational.mk_mem_bk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:49.32539+00:00
-- url     : https://prove2.me/submissions/682acb48-d1f1-4a6b-a936-261460a989fc

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
variable (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
  (hψ : ∀ σ ∈ decAt D v, ψ σ = 1)
namespace GlobalTheory.BKIntegralToRational
theorem _root_.solution (bkP : BK D)
    (z : ReciprocityTheory.Gal.Z1 ((Gen.Trep i s k ψ).comp (Gen.DecV D.nd v).subtype))
    (c : ↥(Loc.GK (bkP.br i v hv).Kw) → Fin D.R.r → ↥(bkP.br i v hv).LL.1)
    (y : ↥(decAt D v) → Fin D.R.r → FractionRing (D.ntw.Ok i k))
    (hc : c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (Gen.PDv bkP i v hv) (Gen.repV bkP i v hv (Gen.Tgl i s)))
    (hy : ∀ g a, Gen.IsImgK bkP i v hv k (c ((bkP.br i v hv).e g) a) (y g a))
    (hz : ∀ g a, (z : ↥(decAt D v) → Fin D.R.r → KmodO (D.ntw.Ok i k)) g a =
      Submodule.Quotient.mk (y g a)) :
    (Submodule.Quotient.mk z : ReciprocityTheory.Gal.H1 _) ∈ Gen.bk bkP i s k ψ v := by
  unfold Gen.bk
  split
  · exact Submodule.subset_span ⟨z, c, y, hc, hy, hz, rfl⟩
  · contradiction
end GlobalTheory.BKIntegralToRational
