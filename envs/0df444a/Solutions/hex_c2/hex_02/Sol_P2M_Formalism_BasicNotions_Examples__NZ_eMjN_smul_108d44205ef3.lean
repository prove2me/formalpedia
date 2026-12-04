-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:53.243534+00:00
-- url     : https://prove2.me/submissions/ebadcae7-7f0a-4849-8774-6f58abfd9057

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_e0.hex_db.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_apply_ca43fd5ddd0a
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (a : D.what₂.LL) (r : C.Ok (E.twI w) 1) (x : M.V)
    (h : E.embW w a = algebraMap (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) r) :
    eMjN D C I E M w j eI (a • x) = r • eMjN D C I E M w j eI x := by
  have : crd D C I E M w j eI (a • x) = r • crd D C I E M w j eI x := funext fun c => by
    show E.embW w (M.b.repr (a • x) (eI c)) = r • E.embW w (M.b.repr x (eI c))
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, h, Algebra.smul_def]
  rw [eMjN_apply, this, map_smul, eMjN_apply]
end Formalism.BasicNotions.Examples₂.NZ
