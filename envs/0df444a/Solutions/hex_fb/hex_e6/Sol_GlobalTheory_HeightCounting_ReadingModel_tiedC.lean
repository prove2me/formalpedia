-- Prove2me | solution 1 for GlobalTheory.HeightCounting.ReadingModel.tiedC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:09.633569+00:00
-- url     : https://prove2.me/submissions/b8c5c641-b7f2-4696-b91c-15fa0851a9aa

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.ReadingModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain
variable {D : D7} {cf : CharFrame D} {b0 b1 : Big D} {Sx : Finset (PlE D.host)} {T : TwR D.LL0 D.nd}
variable (hE : IsEmpty D.nd.Loc) (F : TwF T) (S : RingSpec D cf b0 b1 Sx T)
  (ex : NExp D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)))
  (h0 : ∀ g : G0g D.nd, D.what₂.embLL ((ex.eLL0 g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (th : NTh D.R D.host D.what₂ D.LL0 D.nd (T.ntw hE F (TwL.empty T)) ex)
namespace GlobalTheory.HeightCounting.ReadingModel
theorem _root_.solution (low : Finset ℕ) (hlow : ∀ p ∈ low, placesOver D.host.E p ⊆ ↑Sx)
    (hconj : ∀ P P', P ∈ Sx → IsConjPl D.host P P' → P' ∈ Sx)
    (hk : ∀ (i : (withRings hE F S ex h0 th).ntw.Tw) j b k P, P ∉ (withRings hE F S ex h0 th).ntw.S0 i → ∃ s : Multiset (FractionRing ((withRings hE F S ex h0 th).ntw.O i)),
      (LinearMap.charpoly ((withRings hE F S ex h0 th).ntw.hk i j b k P)).map
        (algebraMap ((withRings hE F S ex h0 th).ntw.O i) (FractionRing ((withRings hE F S ex h0 th).ntw.O i))) =
        (s.map fun a => Polynomial.X - Polynomial.C a).prod)
    (hB : ∀ i j b, LinearMap.range ((withRings hE F S ex h0 th).nexp.embB i j b) =
      (withRings hE F S ex h0 th).nexp.Bsup i j b ⊓
        (NForms.V0 (withRings hE F S ex h0 th) i j b).restrictScalars ((withRings hE F S ex h0 th).ntw.O i))
    (hs : ∀ i (s s' : F.Sig i), F.jS i s = F.jS i s' → F.side i s = F.side i s' →
      (∀ k P, 1 ≤ k → k ≤ D.R.r → IsSplitPl D.host P → P ∉ T.S0 i → F.hEig i s k P = F.hEig i s' k P) → s = s') :
    TwistFrameLowIndexCompatibility (withRings hE F S ex h0 th) (frameC hE F S ex h0 th) low :=
  ⟨fun i => ⟨S.eTw i, S.pl_emb i⟩, S.ringSpec_baseIntegersEquiv_algebraMap, S.ringSpec_baseEmbedding_compatible, S.eO_alg, S.eOk_alg, S.mu_g, hk, S.ringSpec_excludedPlaces_eq, fun _ => hconj, hB, hs,
    fun _ a => PEmpty.elim a, fun _ => hlow⟩
end GlobalTheory.HeightCounting.ReadingModel
