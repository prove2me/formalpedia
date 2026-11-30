-- Prove2me | solution 1 for Hlawka320.advB0Span19p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T22:30:11.032571+00:00
-- url     : https://prove2.me/submissions/c4455cfd-1922-489d-8b6a-9242bb3c709c

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections
import Theorems.hex_70.hex_1f.Thm_Hlawka320_advB0Span19p1Region0
import Theorems.hex_eb.hex_a9.Thm_Hlawka320_advB0Span19p1Region1
import Theorems.hex_ba.hex_8b.Thm_Hlawka320_advB0Span19p1Region2

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

namespace HlawkaSchatten.MiddlePrimal

private theorem sourceRangeCovers (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k

end HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (2057/640 : ℝ)≤p) (hb : p≤(1029/320 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p (120122857/102850000 : ℝ) (26865693/11687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S hFrame
  fin_cases i
  have initialRegion : (tailRatioRanges (1:ℚ)).Contains X (O ⟨0,by decide⟩) (S ⟨0,by decide⟩) := by
    intro j
    have h := hFrame.ordered j
    simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
      And.intro (h.1.trans h.2.1) (And.intro h.2.2 (And.intro h.1 (h.2.1.trans h.2.2)))
  rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers (tailRatioRanges (1:ℚ)) initialRegion 0 false with left0 | right0
  · exact Hlawka320.advB0Span19p1Region1 p ha hb X hFrame left0
  · rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers ((tailRatioRanges (1:ℚ)).bisect 0 false true) right0 1 false with left1 | right1
    · exact Hlawka320.advB0Span19p1Region2 p ha hb X hFrame (Or.inr left1)
    · rcases HlawkaSchatten.MiddlePrimal.sourceRangeCovers (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) right1 0 true with left2 | right2
      · exact Hlawka320.advB0Span19p1Region2 p ha hb X hFrame (Or.inl left2)
      · exact Hlawka320.advB0Span19p1Region0 p ha hb X hFrame right2

#print axioms solution
