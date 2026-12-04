-- Prove2me | solution 1 for Formalism.L2.Col.rll_rho_incl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:34.940595+00:00
-- url     : https://prove2.me/submissions/4207a4e8-7f42-4910-87dc-5584d2cf3402

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_1f.Thm_Formalism_L2_Col_rll_IE_incl_mul
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
namespace Formalism.L2.Col
theorem _root_.solution (P : Pl E) (r : 𝓞 E) (s : 𝒪v) (hm : ιv (algebraMap (𝓞 E) E r) * s.1 ∈ 𝒪v) :
    rll_rho v P ⟨_, hm⟩ = Ideal.Quotient.mk P.asIdeal r * rll_rho v P s := by
  show resS F P ⟨afsplitIE v (ιv (algebraMap (𝓞 E) E r) * s.1), _⟩ = _
  have : (⟨afsplitIE v (ιv (algebraMap (𝓞 E) E r) * s.1), afsplit_IE_int v _ hm⟩ : Formalism.L2.Herm.intAf F E) =
      Formalism.L2.DIV.oToS F E r * ⟨afsplitIE v s.1, afsplit_IE_int v _ s.2⟩ := Subtype.ext (rll_IE_incl_mul v _ _)
  rw [this, map_mul, Formalism.L2.DIV.resS_oToS]
  rfl
end Formalism.L2.Col
